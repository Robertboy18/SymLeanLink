(* ::Package:: *)

(* SymLeanLink.wl: SymLean checks Mathematica's answers, through LeanLink.

   UNTESTED. There was no Wolfram kernel on the machine where this was written (2026-12-10), so
   this file has never been run. What was tested there is the Lean side it drives: every snippet
   this file builds is ordinary Lean source, and the golden snippets in ../golden were compiled
   exactly as LeanImportString compiles them, then read as `env[...]["Term"]` reads them
   (../tests/run.sh). The snippets were assembled by ../tests/snippet.py, which mirrors `snippet`
   below.

   It needs LeanLink 1.3.0 (Lean v4.36.0) and a SymLean main built with the same Lean in the default
   profile (.lake/build). It calls only these LeanLink functions, read at
   WolframInstitute/LeanLink a384168 (file:line in LeanLink/Kernel/Lean.wl unless named):
     LeanImportString[src, "ProjectDir" -> dir]   Lean.wl:2585-2598; its options are LeanImport's,
                                                  Lean.wl:2977. It writes src to a temporary .lean
                                                  file as UTF-8 (Lean.wl:2588) and compiles it with
                                                  `lean -o ... -R ...` (Lean.wl:3036-3110); a
                                                  failed compile issues LeanImport::err and gives
                                                  $Failed (Lean.wl:3094-3101).
     env[name]                                    Lean.wl:3235-3242, a LeanTerm.
     term["Term"]                                 Lean.wl:1373-1381 and 1227-1234: the value of the
                                                  constant read natively (EnvStore.lean:269-278),
                                                  a String literal as LeanLitStr[s] (WXF.lean:153).
                                                  It starts no process.
     LeanVerify[term, "TimeLimit" -> t]           Lean.wl:2616-2636: axioms within propext,
                                                  Quot.sound and Classical.choice, then a kernel
                                                  replay of the module within t seconds; Success
                                                  or Failure.
     LeanFreeEnvironment[env]                     Lean.wl:2959-2973.
   SymLeanCheck returns strings only. It never returns a LeanTerm or a LeanEnvironment, because a
   LeanTerm's summary box calls "TypeForm" (Lean.wl:1850-1854), which starts another lean that
   imports CAS.

   Encodings. The Lean text is read as UTF-8 bytes, not with the stream's default encoding, so that
   a kernel whose $CharacterEncoding is not UTF-8 sends the same text (LeanLink reads Lean sources
   the same way, Lean.wl:670). The report is ASCII, with JSON escapes for every other character,
   and it is parsed from its UTF-8 bytes, as LeanLink parses JSON (Lean.wl:1181-1182). *)

BeginPackage["SymLeanLink`", {"Wolfram`LeanLink`"}];

SymLeanEnvironment::usage = "SymLeanEnvironment[dir] makes SymLeanCheck use the SymLean built in dir (main, Lean v4.36.0, with .lake/build/lib/lean/CAS.olean).";
SymLeanCheck::usage = "SymLeanCheck[expr] evaluates expr, one of Integrate[f, x], Integrate[f, {x, a, b}], Simplify[f], FullSimplify[f] and Limit[f, x -> a], and asks SymLean to prove the result as a Lean theorem. SymLeanCheck[expr, answer] and SymLeanCheck[expr == answer] check answer instead. It gives Success[\"Verified\", ...] (Success[\"Proved\", ...] with \"Verify\" -> False, which skips LeanVerify) or Failure[\"Refused\" | \"Unsupported\" | \"NotVerified\" | \"TimedOut\" | \"Error\", ...], holding strings only.";

SymLeanEnvironment::nocas = "`1` has no built CAS library (.lake/build/lib/lean/CAS.olean).";
SymLeanEnvironment::version = "LeanLink `1` with SymLean pinned to `2`: LeanLink 1.3.0 reads only Lean v4.36.0 builds.";
SymLeanCheck::nodir = "Call SymLeanEnvironment[dir] first.";
SymLeanCheck::nosource = "SymLeanLink.lean was not found next to the wl folder of this file.";

Begin["`Private`"];

(* The Lean text that every snippet inlines, byte for byte as ../tests/snippet.py reads it; this
   file sits in wl/, next to ../SymLeanLink.lean. *)
$source = Quiet[ByteArrayToString[ReadByteArray[FileNameJoin[{DirectoryName[$InputFileName], "..", "SymLeanLink.lean"}]], "UTF-8"]];

$directory = None;

SymLeanEnvironment[dir_String] := Module[{d = ExpandFileName[dir], toolchain, leanlink},
    If[! FileExistsQ[FileNameJoin[{d, ".lake", "build", "lib", "lean", "CAS.olean"}]],
        Message[SymLeanEnvironment::nocas, d]; Return[$Failed]
    ];
    toolchain = StringTrim[ReadString[FileNameJoin[{d, "lean-toolchain"}]]];
    leanlink = PacletObject["Wolfram/LeanLink"]["Version"];
    If[toolchain =!= "leanprover/lean4:v4.36.0" || ! StringStartsQ[leanlink, "1.3."],
        Message[SymLeanEnvironment::version, leanlink, toolchain]
    ];
    $directory = d;
    SymLeanEnvironment[<|"Directory" -> d, "Toolchain" -> toolchain, "LeanLink" -> leanlink|>]
]

SetAttributes[SymLeanCheck, HoldFirst];

Options[SymLeanCheck] = {TimeConstraint -> 600, "Verify" -> True};

SymLeanCheck[Equal[question_, answer_], opts : OptionsPattern[]] := check[HoldComplete[question], answer, opts]

(* An answer is anything but an option or a list of options. *)
SymLeanCheck[question_, answer : Except[_Rule | _RuleDelayed | {(_Rule | _RuleDelayed) ...}], opts : OptionsPattern[]] := check[HoldComplete[question], answer, opts]

SymLeanCheck[question_, opts : OptionsPattern[]] := With[{answer = question}, check[HoldComplete[question], answer, opts]]

(* A Lean string literal, as ../tests/snippet.py writes it. *)
leanString[s_String] := "\"" <> StringReplace[s, {"\\" -> "\\\\", "\"" -> "\\\"", "\n" -> "\\n"}] <> "\""

fullForm[held_HoldComplete] := ToString[FullForm[held], PageWidth -> Infinity]

(* The snippet: as ../tests/snippet.py assembles it, and as ../golden holds it. *)
snippet[held_HoldComplete, answer_] := StringRiffle[{
    "import CAS",
    "set_option autoImplicit false",
    $source,
    "symlean_check claim " <> leanString[fullForm[held]] <> " " <> leanString[fullForm[HoldComplete[answer]]]
}, "\n"]

check[held_HoldComplete, answer_, opts : OptionsPattern[SymLeanCheck]] := Module[
    {limit = OptionValue[SymLeanCheck, {opts}, TimeConstraint], start = AbsoluteTime[], env, text, report, verify, fields},
    If[$directory === None, Message[SymLeanCheck::nodir]; Return[$Failed]];
    If[! StringQ[$source], Message[SymLeanCheck::nosource]; Return[$Failed]];
    env = TimeConstrained[
        LeanImportString[snippet[held, answer], "ProjectDir" -> $directory],
        limit,
        $Aborted
    ];
    If[env === $Aborted,
        Return[Failure["TimedOut", <|"MessageTemplate" -> "Lean did not compile the claim within `1` seconds. A lean process may still be running, and LeanLinkTmp*.lean files and leanlink_* folders may remain in $TemporaryDirectory.", "MessageParameters" -> {limit}|>]]
    ];
    If[! MatchQ[env, _LeanEnvironment],
        Return[Failure["Error", <|"MessageTemplate" -> "Lean did not compile the claim; LeanImport::err has lean's output.", "Result" -> ToString[env]|>]]
    ];
    text = Replace[env["claim_report"]["Term"], {LeanLitStr[s_String] :> s, _ -> None}];
    report = If[StringQ[text], ImportByteArray[StringToByteArray[text, "UTF-8"], "RawJSON"], $Failed];
    If[! AssociationQ[report],
        LeanFreeEnvironment[env];
        Return[Failure["Error", <|"MessageTemplate" -> "The compiled claim has no readable report.", "Report" -> If[StringQ[text], text, Missing["NotAvailable"]]|>]]
    ];
    fields = <|
        "Question" -> ToString[Extract[held, 1, HoldForm], InputForm],
        "Answer" -> ToString[answer, InputForm],
        "Statement" -> Lookup[report, "statement", Missing["NotStated"]],
        "Conditions" -> Lookup[report, "conditions", Null],
        "Witness" -> Lookup[report, "witness", Null],
        "SymLean" -> Lookup[report, "symlean", Null],
        "Tactic" -> Lookup[report, "tactic", Null],
        "Reason" -> Lookup[report, "reason", Null]
    |>;
    (* LeanVerify gets what is left of the time limit; its native kernel replay can overrun it. *)
    verify = If[report["status"] === "verified" && TrueQ[OptionValue[SymLeanCheck, {opts}, "Verify"]],
        LeanVerify[env["claim"], "TimeLimit" -> Max[1, limit - (AbsoluteTime[] - start)]],
        None
    ];
    LeanFreeEnvironment[env];
    Switch[report["status"],
        "verified",
            Which[
                verify === None,
                    Success["Proved", Join[<|"MessageTemplate" -> "SymLean proved the statement (LeanVerify not run).", "Axioms" -> report["axioms"]|>, fields]],
                MatchQ[verify, _Success],
                    Success["Verified", Join[<|"MessageTemplate" -> "SymLean proved the statement, and LeanVerify accepts it.", "Axioms" -> verify["Axioms"]|>, fields]],
                True,
                    Failure["NotVerified", Join[<|"MessageTemplate" -> "SymLean proved the statement, but LeanVerify did not accept it.", "LeanVerify" -> ToString[verify]|>, fields]]
            ],
        "refused",
            Failure["Refused", Join[<|"MessageTemplate" -> "SymLean did not prove the statement, or SymLeanCheck did not try it (see Reason). That does not show it is false."|>, fields]],
        "unsupported",
            Failure["Unsupported", Join[<|"MessageTemplate" -> "SymLeanCheck does not state this claim."|>, fields]],
        _,
            Failure["Error", Join[<|"MessageTemplate" -> "The claim could not be checked."|>, fields]]
    ]
]

End[];

EndPackage[];
