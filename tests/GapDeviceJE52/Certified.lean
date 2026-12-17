import GapDeviceJE52.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE52.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE52 "article.tex" using GapDeviceJE52.Proofs
