import GapDeviceJE30.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE30.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE30 "article.tex" using GapDeviceJE30.Proofs
