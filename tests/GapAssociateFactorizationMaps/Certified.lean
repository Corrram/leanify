import GapAssociateFactorizationMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAssociateFactorizationMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAssociateFactorizationMaps "article.tex" using GapAssociateFactorizationMaps.Proofs
