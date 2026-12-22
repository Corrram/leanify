import GapDeviceJE40.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE40.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE40 "article.tex" using GapDeviceJE40.Proofs
