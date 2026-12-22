import GapDeviceJE13.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE13.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE13 "article.tex" using GapDeviceJE13.Proofs
