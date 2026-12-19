import GapCategoricalPullbackSquareComponent.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCategoricalPullbackSquareComponent.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCategoricalPullbackSquareComponent "article.tex" using GapCategoricalPullbackSquareComponent.Proofs
