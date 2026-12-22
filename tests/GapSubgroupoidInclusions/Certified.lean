import GapSubgroupoidInclusions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSubgroupoidInclusions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSubgroupoidInclusions "article.tex" using GapSubgroupoidInclusions.Proofs
