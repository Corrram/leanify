import GapDeviceJE48.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE48.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE48 "article.tex" using GapDeviceJE48.Proofs
