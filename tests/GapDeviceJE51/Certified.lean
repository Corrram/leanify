import GapDeviceJE51.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE51.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE51 "article.tex" using GapDeviceJE51.Proofs
