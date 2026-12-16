import GapDeviceJE17.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE17.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE17 "article.tex" using GapDeviceJE17.Proofs
