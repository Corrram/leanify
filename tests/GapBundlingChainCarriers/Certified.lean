import GapBundlingChainCarriers.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBundlingChainCarriers.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBundlingChainCarriers "article.tex" using GapBundlingChainCarriers.Proofs
