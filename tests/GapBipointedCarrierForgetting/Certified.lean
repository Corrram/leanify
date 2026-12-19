import GapBipointedCarrierForgetting.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBipointedCarrierForgetting.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBipointedCarrierForgetting "article.tex" using GapBipointedCarrierForgetting.Proofs
