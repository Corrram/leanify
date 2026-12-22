import GapAbelianCoconeValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAbelianCoconeValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAbelianCoconeValues "article.tex" using GapAbelianCoconeValues.Proofs
