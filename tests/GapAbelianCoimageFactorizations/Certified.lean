import GapAbelianCoimageFactorizations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAbelianCoimageFactorizations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAbelianCoimageFactorizations "article.tex" using GapAbelianCoimageFactorizations.Proofs
