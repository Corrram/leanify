import GapRestrictedModuleObjectMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRestrictedModuleObjectMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRestrictedModuleObjectMaps "article.tex" using GapRestrictedModuleObjectMaps.Proofs
