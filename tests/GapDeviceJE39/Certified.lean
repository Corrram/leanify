import GapDeviceJE39.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE39.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE39 "article.tex" using GapDeviceJE39.Proofs
