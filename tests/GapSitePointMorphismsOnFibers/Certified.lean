import GapSitePointMorphismsOnFibers.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSitePointMorphismsOnFibers.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSitePointMorphismsOnFibers "article.tex" using GapSitePointMorphismsOnFibers.Proofs
