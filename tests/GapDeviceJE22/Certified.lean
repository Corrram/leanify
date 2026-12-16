import GapDeviceJE22.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE22.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE22 "article.tex" using GapDeviceJE22.Proofs
