import GapLeftExtensionUnitRemoval.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftExtensionUnitRemoval.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftExtensionUnitRemoval "article.tex" using GapLeftExtensionUnitRemoval.Proofs
