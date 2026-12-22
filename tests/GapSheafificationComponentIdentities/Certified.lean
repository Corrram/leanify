import GapSheafificationComponentIdentities.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSheafificationComponentIdentities.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSheafificationComponentIdentities "article.tex" using GapSheafificationComponentIdentities.Proofs
