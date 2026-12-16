import GapDeviceJE29.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE29.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE29 "article.tex" using GapDeviceJE29.Proofs
