import GapExtensionBaseChanges.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapExtensionBaseChanges.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapExtensionBaseChanges "article.tex" using GapExtensionBaseChanges.Proofs
