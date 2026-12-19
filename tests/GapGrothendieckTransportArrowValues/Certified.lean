import GapGrothendieckTransportArrowValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGrothendieckTransportArrowValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGrothendieckTransportArrowValues "article.tex" using GapGrothendieckTransportArrowValues.Proofs
