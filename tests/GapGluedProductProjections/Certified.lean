import GapGluedProductProjections.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGluedProductProjections.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGluedProductProjections "article.tex" using GapGluedProductProjections.Proofs
