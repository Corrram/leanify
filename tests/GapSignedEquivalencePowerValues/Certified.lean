import GapSignedEquivalencePowerValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSignedEquivalencePowerValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSignedEquivalencePowerValues "article.tex" using GapSignedEquivalencePowerValues.Proofs
