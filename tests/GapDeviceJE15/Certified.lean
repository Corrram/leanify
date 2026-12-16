import GapDeviceJE15.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE15.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE15 "article.tex" using GapDeviceJE15.Proofs
