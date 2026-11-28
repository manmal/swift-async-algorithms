import Shells.Generated

open Swift

namespace Shells

structure ContinuationShell where
  name : String
  success : String
  core : String
  cancellationError : Expr

def ContinuationShell.coreType (shell : ContinuationShell) : Ty :=
  .named shell.core [.named "CheckedContinuation" [shell.success, .existential "Error"], shell.success]

def ContinuationShell.waitForRaw : Expr :=
  callWithTrailingClosure "withCheckedThrowingContinuation" []
    (.mk (.parameters ["raw"]) (.inline (.expression (call "send" [call (.implicitMember "wait") ["raw"]]))))

def ContinuationShell.sendBody (shell : ContinuationShell) : List Stmt := [
      .binding .letKeyword "action" none (lockedTransition "Core"),
      .switchStatement "action" [
        caseLines [.enumCase "nothing" []] [.returnStatement (.literal (.boolean false))],
        caseLines [.enumCase "resume" [.enumCase "returning" [.valueBinding "raw", .valueBinding "value"]]] [
          .expression (call (.member "raw" "resume") [labeled "returning" "value"]),
          .returnStatement (.literal (.boolean false))
        ],
        caseLines [.enumCase "resume" [.enumCase "throwing" [.valueBinding "raw"]]] [
          .expression (call (.member "raw" "resume") [labeled "throwing" shell.cancellationError]),
          .returnStatement (.literal (.boolean false))
        ],
        caseLines [.enumCase "report" [.valueBinding "delivered"]] [.returnStatement "delivered"],
        caseLines [.enumCase "deliver" [.valueBinding "raw", .valueBinding "value"]] [
          .expression (call (.member "raw" "resume") [labeled "returning" "value"]),
          .returnStatement (.literal (.boolean true))
        ],
        caseLines [.enumCase "trap" [.valueBinding "message"]] [.expression (call "preconditionFailure" ["message"])]
      ]
    ]

def ContinuationShell.send (shell : ContinuationShell) : Decl :=
  .function
    { attributes := ["discardableResult"], name := .function "send",
      parameters := [{ label := some "_", name := "event", type := .member "Core" "Event" }], result := some "Bool" }
    (.lines shell.sendBody)

def ContinuationShell.resumeBody : List Stmt :=
  [.expression (call "send" [call (.implicitMember "resume") ["value"]])]

def ContinuationShell.resumeDeclaration (shell : ContinuationShell) : Decl :=
  .function
    { attributes := ["discardableResult"], modifiers := ["public"], name := .function "resume",
      parameters := [{ label := some "returning", name := "value", type := shell.success }],
      result := some "Bool" }
    (.lines ContinuationShell.resumeBody)

def ContinuationShell.sourceFile (shell : ContinuationShell) : SourceFile :=
  generated {
    path := shell.name ++ ".swift"
    declarations := [
      .importModule "Synchronization",
      .blankLine,
      .type
        { modifiers := ["public", "final"], keyword := .classKeyword, name := shell.name,
          genericParameters := [{ name := shell.success, constraint := some "Sendable" }], inheritance := ["Sendable"] }
        ([
          .typeAlias [] "Core" shell.coreType,
          .storedProperty
            { keyword := .letKeyword, name := "state",
              initializer := some (call (.typeReference (.named "Mutex" [.member "Core" "State"])) [Argument.mk none (.implicitMember "idle")]) },
          .function { modifiers := ["public"], name := .initializer } (.lines []),
          .function { modifiers := ["public"], name := .function "wait", isAsync := true, result := some shell.success }
            (.lines [.expression (.tryOperator .force (.awaitOperator ContinuationShell.waitForRaw))]),
          .function
            { modifiers := ["public"], name := .function "waitUnlessCancelled", isAsync := true, throws := .untyped,
              result := some shell.success }
            (.lines [.expression (.tryOperator .propagate (.awaitOperator (callOnOwnLines "withTaskCancellationHandler" [
              labeled "operation" (.closure (.mk .none (.inline (.expression
                (.tryOperator .propagate (.awaitOperator ContinuationShell.waitForRaw)))))),
              labeled "onCancel" (.closure (.mk .none (.inline (.expression (call "send" [Argument.mk none (.implicitMember "cancel")])))))
            ])))]),
          shell.resumeDeclaration,
          shell.send
        ].intersperse .blankLine)
    ]
  }

end Shells
