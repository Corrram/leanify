import GapSubgraphData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSubgraphData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSubgraphData "article.tex" using GapSubgraphData.Proofs
