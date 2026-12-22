import GapIntermediateComposita.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIntermediateComposita.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIntermediateComposita "article.tex" using GapIntermediateComposita.Proofs
