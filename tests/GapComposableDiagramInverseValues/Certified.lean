import GapComposableDiagramInverseValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapComposableDiagramInverseValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapComposableDiagramInverseValues "article.tex" using GapComposableDiagramInverseValues.Proofs
