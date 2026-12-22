import GapNestedFieldImages.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNestedFieldImages.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNestedFieldImages "article.tex" using GapNestedFieldImages.Proofs
