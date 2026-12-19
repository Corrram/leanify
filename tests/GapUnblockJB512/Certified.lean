import GapUnblockJB512.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB512.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB512 "article.tex" using GapUnblockJB512.Proofs
