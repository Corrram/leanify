import GapDeviceJE16.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE16.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE16 "article.tex" using GapDeviceJE16.Proofs
