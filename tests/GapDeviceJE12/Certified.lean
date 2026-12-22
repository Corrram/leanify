import GapDeviceJE12.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE12.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE12 "article.tex" using GapDeviceJE12.Proofs
