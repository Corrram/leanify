import Leanify.Meta
import Leanify.Library.Fields

/-! The vocabulary of the field `types` as a literal, which the kernel checks by evaluating it. The
audit of an article with this vocabulary (`leanify audit`) imports this module, so that the kernel
evaluates the vocabulary once, where this module is built, and not once for every article. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

#leanify_vocabulary Leanify.Audited.types Leanify.Fields.select ["types"]
