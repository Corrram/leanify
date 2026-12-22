import GapBeckSplitEqualizerAgreementValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBeckSplitEqualizerAgreementValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBeckSplitEqualizerAgreementValues "article.tex" using GapBeckSplitEqualizerAgreementValues.Proofs
