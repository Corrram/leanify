import GapElementaryWitnessConditions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapElementaryWitnessConditions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapElementaryWitnessConditions "article.tex" using GapElementaryWitnessConditions.Proofs
