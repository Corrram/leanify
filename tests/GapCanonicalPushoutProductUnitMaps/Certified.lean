import GapCanonicalPushoutProductUnitMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCanonicalPushoutProductUnitMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCanonicalPushoutProductUnitMaps "article.tex" using GapCanonicalPushoutProductUnitMaps.Proofs
