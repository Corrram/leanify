import GapAdicIntegralResidues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdicIntegralResidues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdicIntegralResidues "article.tex" using GapAdicIntegralResidues.Proofs
