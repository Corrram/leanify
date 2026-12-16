import GapDeviceJE33.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE33.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE33 "article.tex" using GapDeviceJE33.Proofs
