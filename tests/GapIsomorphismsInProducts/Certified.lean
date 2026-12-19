import GapIsomorphismsInProducts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIsomorphismsInProducts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIsomorphismsInProducts "article.tex" using GapIsomorphismsInProducts.Proofs
