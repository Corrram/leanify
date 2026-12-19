import GapDividedPowerSubidealCarriers.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDividedPowerSubidealCarriers.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDividedPowerSubidealCarriers "article.tex" using GapDividedPowerSubidealCarriers.Proofs
