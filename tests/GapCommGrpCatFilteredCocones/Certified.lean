import GapCommGrpCatFilteredCocones.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCommGrpCatFilteredCocones.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCommGrpCatFilteredCocones "article.tex" using GapCommGrpCatFilteredCocones.Proofs
