import GapDeviceJE31.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE31.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE31 "article.tex" using GapDeviceJE31.Proofs
