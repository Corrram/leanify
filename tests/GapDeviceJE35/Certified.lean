import GapDeviceJE35.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE35.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE35 "article.tex" using GapDeviceJE35.Proofs
