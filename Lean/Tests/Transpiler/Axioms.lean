import Tests.Transpiler.Samples

/-!
# Sample Validation Axiom Checks

In this file, we use `#guard_msgs` with `#print axioms` to check every `swift_validation` theorem in `Tests.Transpiler.Samples`.
Each theorem must depend only on `propext`, `Classical.choice`, and `Quot.sound`.
Each `info:` block directly before `#guard_msgs` is the expected compiler output, not a documentation comment.
-/

/--
info: 'Tests.Transpiler.Buffer.canOffer.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Buffer.canOffer.swift_validation

/--
info: 'Tests.Transpiler.Buffer.transition.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Buffer.transition.swift_validation

/--
info: 'Tests.Transpiler.Buffer.outcome.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Buffer.outcome.swift_validation

/--
info: 'Tests.Transpiler.Buffer.unwrap.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Buffer.unwrap.swift_validation

/--
info: 'Tests.Transpiler.Buffer.describe.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Buffer.describe.swift_validation

/--
info: 'Tests.Transpiler.Queue.firstOrNone.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Queue.firstOrNone.swift_validation

/--
info: 'Tests.Transpiler.Queue.dropHead.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Queue.dropHead.swift_validation

/--
info: 'Tests.Transpiler.Queue.keepAll.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Queue.keepAll.swift_validation

/--
info: 'Tests.Transpiler.Queue.remaining.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Queue.remaining.swift_validation

/--
info: 'Tests.Transpiler.Queue.labelled.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Queue.labelled.swift_validation

/--
info: 'Tests.Transpiler.Queue.total.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Queue.total.swift_validation

/--
info: 'Tests.Transpiler.Queue.enqueue.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Queue.enqueue.swift_validation

/--
info: 'Tests.Transpiler.Queue.push.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Queue.push.swift_validation

/--
info: 'Tests.Transpiler.Queue.hasElements.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Queue.hasElements.swift_validation

/--
info: 'Tests.Transpiler.Queue.pick.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Queue.pick.swift_validation

/--
info: 'Tests.Transpiler.Queue.countOf.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Queue.countOf.swift_validation

/--
info: 'Tests.Transpiler.Signal.invert.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Signal.invert.swift_validation

/--
info: 'Tests.Transpiler.Signal.emitBoth.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Signal.emitBoth.swift_validation

/--
info: 'Tests.Transpiler.Relay.forward.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Relay.forward.swift_validation

/--
info: 'Tests.Transpiler.Manual.choose.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Manual.choose.swift_validation

/--
info: 'Tests.Transpiler.Nested.classify.swift_validation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Transpiler.Nested.classify.swift_validation
