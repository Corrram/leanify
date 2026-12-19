import GapPresievePushforwardFactorValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPresievePushforwardFactorValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPresievePushforwardFactorValues "article.tex" using GapPresievePushforwardFactorValues.Proofs
