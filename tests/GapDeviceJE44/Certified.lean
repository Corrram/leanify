import GapDeviceJE44.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE44.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE44 "article.tex" using GapDeviceJE44.Proofs
