import GapRackGeneratorActions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRackGeneratorActions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRackGeneratorActions "article.tex" using GapRackGeneratorActions.Proofs
