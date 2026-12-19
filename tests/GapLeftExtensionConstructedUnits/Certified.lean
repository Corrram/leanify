import GapLeftExtensionConstructedUnits.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftExtensionConstructedUnits.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftExtensionConstructedUnits "article.tex" using GapLeftExtensionConstructedUnits.Proofs
