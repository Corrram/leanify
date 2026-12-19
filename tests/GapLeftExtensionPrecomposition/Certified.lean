import GapLeftExtensionPrecomposition.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftExtensionPrecomposition.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftExtensionPrecomposition "article.tex" using GapLeftExtensionPrecomposition.Proofs
