import GapDeviceJE41.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE41.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE41 "article.tex" using GapDeviceJE41.Proofs
