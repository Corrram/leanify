import GapDeviceJE46.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE46.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE46 "article.tex" using GapDeviceJE46.Proofs
