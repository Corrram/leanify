import GapDeviceJE58.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE58.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE58 "article.tex" using GapDeviceJE58.Proofs
