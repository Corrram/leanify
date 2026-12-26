import SemiCutting.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `SemiCutting.certificate`: every claim of `article.tex` that is read holds, and every definition is well
defined. The command writes `article.leanify.json`, `article.leanify.md` and `article.leanify.tex`. -/

#leanify_certify SemiCutting "article.tex" using SemiCutting.Proofs
