import GapSubfunctorEqualizerLifts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSubfunctorEqualizerLifts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSubfunctorEqualizerLifts "article.tex" using GapSubfunctorEqualizerLifts.Proofs
