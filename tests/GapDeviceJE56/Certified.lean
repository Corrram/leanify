import GapDeviceJE56.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE56.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE56 "article.tex" using GapDeviceJE56.Proofs
