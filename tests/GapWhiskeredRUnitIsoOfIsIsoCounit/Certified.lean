import GapWhiskeredRUnitIsoOfIsIsoCounit.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapWhiskeredRUnitIsoOfIsIsoCounit.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapWhiskeredRUnitIsoOfIsIsoCounit "article.tex" using GapWhiskeredRUnitIsoOfIsIsoCounit.Proofs
