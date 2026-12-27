import NLA.AC12.FastPacked

open NLA.AC12
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def parent : Nat := 0xff9e80017e80ff9e80017e80ff9e80017e80ff9e80000000ff9e80017e80ff9e80000000ff9e80000000000000000000ff9e80017e80ff9e80000000ff9e80000000000000000000ff9e80000000000000000000000000000000000000000000ff9e80017e80ff9e80000000ff9e80000000000000000000ff9e80000000000000000000000000000000000000000000ff9e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff8f8001d880ff8f80000000ff8f80000000000000000000ff8f80000000000000000000000000000000000000000000ff8f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff8f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff7900027600ff7900000000ff7900000000000000000000ff7900000000000000000000000000000000000000000000ff7900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff7900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff6280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff7900027600ff7900000000ff7900000000000000000000ff7900000000000000000000000000000000000000000000ff7900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff7900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff6280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff6280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def outputs : ReplayIndex (List Nat) := .branch (.branch (.branch (.branch (.leaf [1170, 1170, 1170, 1170,
  1170, 1170, 1170, 1260, 1260, 1260, 8820]) (.leaf [2700, 2700, 2700, 2700, 2700, 2700, 2700, 3150, 3780, 3780,
  8820])) (.branch (.leaf [1170, 1170, 1170, 1170, 1170, 1170, 1170, 1890, 1890, 2520, 2520]) (.leaf [2160, 2160,
  2160, 2160, 2160, 2160, 2160, 2520, 3150, 3780, 6300]))) (.branch (.branch (.leaf [1770, 1770, 1770, 1770, 1770,
  1770, 2070, 2160, 2610, 3240, 4770]) (.leaf [1710, 1710, 1710, 1710, 1710, 1710, 1710, 2520, 2520, 3150, 4410]))
  (.branch (.leaf [1620, 1620, 1620, 1620, 1620, 1620, 1620, 1890, 3150, 3150, 3780]) (.branch (.leaf [2310, 2310,
  2310, 2310, 2310, 2310, 2700, 2700, 3240, 3240, 7290]) (.leaf [1920, 1920, 1920, 1920, 1920, 2250, 2310, 2310,
  2700, 2700, 5760]))))) (.branch (.branch (.branch (.leaf [1380, 1380, 1380, 1380, 1380, 1620, 1770, 1770, 2070,
  2700, 3240]) (.leaf [1530, 1530, 1530, 1530, 1800, 1920, 1920, 1920, 2160, 2160, 4230])) (.branch (.leaf [1140,
  1140, 1140, 1350, 1530, 1530, 1530, 1530, 1620, 1620, 2700]) (.leaf [1860, 1860, 1860, 1860, 1860, 1860, 2250,
  2610, 2610, 2700, 5400]))) (.branch (.branch (.leaf [1320, 1320, 1320, 1320, 1320, 1320, 1710, 1980, 2070, 2610,
  2880]) (.leaf [1230, 1230, 1230, 1230, 1230, 1230, 1440, 1620, 2250, 2610, 2610])) (.branch (.leaf [1470, 1470,
  1470, 1470, 1470, 1860, 1860, 2070, 2070, 2250, 3870]) (.branch (.leaf [1080, 1080, 1080, 1080, 1470, 1470, 1470,
  1530, 1530, 1800, 2340]) (.leaf [2250, 2250, 2250, 2250, 2250, 2250, 2250, 3150, 3150, 3150, 6930])))))
private def tree : SignTree TerminalLeaf := .split 0 (.split 7 (.split 8 (.split 6 (.split 1 (.split 2 (.split 3
  (.split 4 (.split 5 (.split 9 (.leaf (.profile 16)) (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned)) (.leaf
  .pruned)) (.split 3 (.leaf .pruned) (.leaf .pruned))) (.split 2 (.split 3 (.leaf .pruned) (.leaf .pruned))
  (.split 3 (.leaf .pruned) (.leaf .pruned)))) (.split 1 (.split 2 (.split 3 (.leaf .pruned) (.leaf .pruned))
  (.split 3 (.leaf .pruned) (.leaf .pruned))) (.split 2 (.split 3 (.leaf .pruned) (.leaf .pruned)) (.split 3 (.leaf
  .pruned) (.split 4 (.leaf .pruned) (.split 5 (.leaf .pruned) (.split 9 (.leaf .pruned) (.leaf (.profile
  27))))))))) (.split 6 (.split 1 (.split 2 (.leaf .pruned) (.split 3 (.leaf .pruned) (.leaf .pruned))) (.split 2
  (.split 3 (.leaf .pruned) (.leaf .pruned)) (.split 3 (.leaf .pruned) (.split 4 (.leaf .pruned) (.split 5 (.leaf
  .pruned) (.split 9 (.leaf .pruned) (.leaf (.profile 19)))))))) (.split 1 (.split 2 (.split 3 (.leaf .pruned)
  (.leaf .pruned)) (.split 3 (.leaf .pruned) (.split 4 (.leaf .pruned) (.split 5 (.leaf .pruned) (.split 9 (.leaf
  .pruned) (.leaf (.profile 17))))))) (.split 2 (.split 3 (.leaf .pruned) (.split 4 (.leaf .pruned) (.split 5
  (.leaf .pruned) (.split 9 (.leaf .pruned) (.leaf (.profile 17)))))) (.split 3 (.split 4 (.leaf .pruned) (.split 5
  (.leaf .pruned) (.split 9 (.leaf .pruned) (.leaf (.profile 17))))) (.split 4 (.split 5 (.leaf .pruned) (.split 9
  (.leaf .pruned) (.leaf (.profile 17)))) (.split 5 (.split 9 (.leaf .pruned) (.leaf (.profile 17))) (.split 9
  (.leaf (.profile 17)) (.leaf (.profile 18)))))))))) (.split 8 (.split 6 (.split 1 (.split 2 (.leaf .pruned)
  (.split 3 (.leaf .pruned) (.leaf .pruned))) (.split 2 (.split 3 (.leaf .pruned) (.leaf .pruned)) (.split 3 (.leaf
  .pruned) (.split 4 (.leaf .pruned) (.split 5 (.leaf .pruned) (.split 9 (.leaf .pruned) (.leaf (.profile
  19)))))))) (.split 1 (.split 2 (.split 3 (.leaf .pruned) (.leaf .pruned)) (.split 3 (.leaf .pruned) (.split 4
  (.leaf .pruned) (.split 5 (.leaf .pruned) (.split 9 (.leaf .pruned) (.leaf (.profile 17))))))) (.split 2 (.split
  3 (.leaf .pruned) (.split 4 (.leaf .pruned) (.split 5 (.leaf .pruned) (.split 9 (.leaf .pruned) (.leaf (.profile
  17)))))) (.split 3 (.split 4 (.leaf .pruned) (.split 5 (.leaf .pruned) (.split 9 (.leaf .pruned) (.leaf (.profile
  17))))) (.split 4 (.split 5 (.leaf .pruned) (.split 9 (.leaf .pruned) (.leaf (.profile 17)))) (.split 5 (.split 9
  (.leaf .pruned) (.leaf (.profile 17))) (.split 9 (.leaf (.profile 17)) (.leaf (.profile 18))))))))) (.split 6
  (.split 1 (.split 2 (.split 3 (.leaf .pruned) (.split 4 (.leaf .pruned) (.split 5 (.leaf .pruned) (.split 9
  (.leaf .pruned) (.leaf (.profile 47)))))) (.split 3 (.split 4 (.leaf .pruned) (.split 5 (.leaf .pruned) (.split 9
  (.leaf .pruned) (.leaf (.profile 47))))) (.split 4 (.split 5 (.leaf .pruned) (.split 9 (.leaf .pruned) (.leaf
  (.profile 47)))) (.split 5 (.split 9 (.leaf .pruned) (.leaf (.profile 47))) (.split 9 (.leaf (.profile 47))
  (.leaf (.profile 23))))))) (.split 2 (.split 3 (.split 4 (.leaf .pruned) (.split 5 (.leaf .pruned) (.split 9
  (.leaf .pruned) (.leaf (.profile 47))))) (.split 4 (.split 5 (.leaf .pruned) (.split 9 (.leaf .pruned) (.leaf
  (.profile 47)))) (.split 5 (.split 9 (.leaf .pruned) (.leaf (.profile 47))) (.split 9 (.leaf (.profile 47))
  (.leaf (.profile 23)))))) (.split 3 (.split 4 (.split 5 (.leaf .pruned) (.split 9 (.leaf .pruned) (.leaf
  (.profile 47)))) (.split 5 (.split 9 (.leaf .pruned) (.leaf (.profile 47))) (.split 9 (.leaf (.profile 47))
  (.leaf (.profile 23))))) (.split 4 (.split 5 (.split 9 (.leaf .pruned) (.leaf (.profile 47))) (.split 9 (.leaf
  (.profile 47)) (.leaf (.profile 23)))) (.split 5 (.split 9 (.leaf (.profile 47)) (.leaf (.profile 23))) (.split 9
  (.leaf (.profile 23)) (.leaf (.profile 29)))))))) (.split 1 (.split 2 (.split 3 (.split 4 (.leaf .pruned) (.split
  5 (.leaf .pruned) (.split 9 (.leaf .pruned) (.leaf (.profile 21))))) (.split 4 (.split 5 (.leaf .pruned) (.split
  9 (.leaf .pruned) (.leaf (.profile 21)))) (.split 5 (.split 9 (.leaf .pruned) (.leaf (.profile 21))) (.split 9
  (.leaf (.profile 21)) (.leaf (.profile 25)))))) (.split 3 (.split 4 (.split 5 (.leaf .pruned) (.split 9 (.leaf
  .pruned) (.leaf (.profile 21)))) (.split 5 (.split 9 (.leaf .pruned) (.leaf (.profile 21))) (.split 9 (.leaf
  (.profile 21)) (.leaf (.profile 25))))) (.split 4 (.split 5 (.split 9 (.leaf .pruned) (.leaf (.profile 21)))
  (.split 9 (.leaf (.profile 21)) (.leaf (.profile 25)))) (.split 5 (.split 9 (.leaf (.profile 21)) (.leaf
  (.profile 25))) (.split 9 (.leaf (.profile 25)) (.leaf (.profile 62))))))) (.split 2 (.split 3 (.split 4 (.split
  5 (.leaf .pruned) (.split 9 (.leaf .pruned) (.leaf (.profile 21)))) (.split 5 (.split 9 (.leaf .pruned) (.leaf
  (.profile 21))) (.split 9 (.leaf (.profile 21)) (.leaf (.profile 25))))) (.split 4 (.split 5 (.split 9 (.leaf
  .pruned) (.leaf (.profile 21))) (.split 9 (.leaf (.profile 21)) (.leaf (.profile 25)))) (.split 5 (.split 9
  (.leaf (.profile 21)) (.leaf (.profile 25))) (.split 9 (.leaf (.profile 25)) (.leaf (.profile 62)))))) (.split 3
  (.split 4 (.split 5 (.split 9 (.leaf .pruned) (.leaf (.profile 21))) (.split 9 (.leaf (.profile 21)) (.leaf
  (.profile 25)))) (.split 5 (.split 9 (.leaf (.profile 21)) (.leaf (.profile 25))) (.split 9 (.leaf (.profile 25))
  (.leaf (.profile 62))))) (.split 4 (.split 5 (.split 9 (.leaf (.profile 21)) (.leaf (.profile 25))) (.split 9
  (.leaf (.profile 25)) (.leaf (.profile 62)))) (.split 5 (.split 9 (.leaf (.profile 25)) (.leaf (.profile 62)))
  (.split 9 (.leaf (.profile 62)) (.leaf (.profile 46))))))))))) (.split 7 (.split 8 (.split 6 (.split 1 (.split 2
  (.split 3 (.split 4 (.split 5 (.split 9 (.leaf (.profile 24)) (.leaf (.profile 46))) (.split 9 (.leaf (.profile
  46)) (.leaf (.profile 62)))) (.split 5 (.split 9 (.leaf (.profile 46)) (.leaf (.profile 62))) (.split 9 (.leaf
  (.profile 62)) (.leaf (.profile 25))))) (.split 4 (.split 5 (.split 9 (.leaf (.profile 46)) (.leaf (.profile
  62))) (.split 9 (.leaf (.profile 62)) (.leaf (.profile 25)))) (.split 5 (.split 9 (.leaf (.profile 62)) (.leaf
  (.profile 25))) (.split 9 (.leaf (.profile 25)) (.leaf (.profile 21)))))) (.split 3 (.split 4 (.split 5 (.split 9
  (.leaf (.profile 46)) (.leaf (.profile 62))) (.split 9 (.leaf (.profile 62)) (.leaf (.profile 25)))) (.split 5
  (.split 9 (.leaf (.profile 62)) (.leaf (.profile 25))) (.split 9 (.leaf (.profile 25)) (.leaf (.profile 21)))))
  (.split 4 (.split 5 (.split 9 (.leaf (.profile 62)) (.leaf (.profile 25))) (.split 9 (.leaf (.profile 25)) (.leaf
  (.profile 21)))) (.split 5 (.split 9 (.leaf (.profile 25)) (.leaf (.profile 21))) (.split 9 (.leaf (.profile 21))
  (.leaf .pruned)))))) (.split 2 (.split 3 (.split 4 (.split 5 (.split 9 (.leaf (.profile 46)) (.leaf (.profile
  62))) (.split 9 (.leaf (.profile 62)) (.leaf (.profile 25)))) (.split 5 (.split 9 (.leaf (.profile 62)) (.leaf
  (.profile 25))) (.split 9 (.leaf (.profile 25)) (.leaf (.profile 21))))) (.split 4 (.split 5 (.split 9 (.leaf
  (.profile 62)) (.leaf (.profile 25))) (.split 9 (.leaf (.profile 25)) (.leaf (.profile 21)))) (.split 5 (.split 9
  (.leaf (.profile 25)) (.leaf (.profile 21))) (.split 9 (.leaf (.profile 21)) (.leaf .pruned))))) (.split 3
  (.split 4 (.split 5 (.split 9 (.leaf (.profile 62)) (.leaf (.profile 25))) (.split 9 (.leaf (.profile 25)) (.leaf
  (.profile 21)))) (.split 5 (.split 9 (.leaf (.profile 25)) (.leaf (.profile 21))) (.split 9 (.leaf (.profile 21))
  (.leaf .pruned)))) (.split 4 (.split 5 (.split 9 (.leaf (.profile 25)) (.leaf (.profile 21))) (.split 9 (.leaf
  (.profile 21)) (.leaf .pruned))) (.split 5 (.split 9 (.leaf (.profile 21)) (.leaf .pruned)) (.leaf .pruned))))))
  (.split 1 (.split 2 (.split 3 (.split 4 (.split 5 (.split 9 (.leaf (.profile 63)) (.leaf (.profile 29))) (.split
  9 (.leaf (.profile 29)) (.leaf (.profile 23)))) (.split 5 (.split 9 (.leaf (.profile 29)) (.leaf (.profile 23)))
  (.split 9 (.leaf (.profile 23)) (.leaf (.profile 47))))) (.split 4 (.split 5 (.split 9 (.leaf (.profile 29))
  (.leaf (.profile 23))) (.split 9 (.leaf (.profile 23)) (.leaf (.profile 47)))) (.split 5 (.split 9 (.leaf
  (.profile 23)) (.leaf (.profile 47))) (.split 9 (.leaf (.profile 47)) (.leaf .pruned))))) (.split 3 (.split 4
  (.split 5 (.split 9 (.leaf (.profile 29)) (.leaf (.profile 23))) (.split 9 (.leaf (.profile 23)) (.leaf (.profile
  47)))) (.split 5 (.split 9 (.leaf (.profile 23)) (.leaf (.profile 47))) (.split 9 (.leaf (.profile 47)) (.leaf
  .pruned)))) (.split 4 (.split 5 (.split 9 (.leaf (.profile 23)) (.leaf (.profile 47))) (.split 9 (.leaf (.profile
  47)) (.leaf .pruned))) (.split 5 (.split 9 (.leaf (.profile 47)) (.leaf .pruned)) (.leaf .pruned))))) (.split 2
  (.split 3 (.split 4 (.split 5 (.split 9 (.leaf (.profile 29)) (.leaf (.profile 23))) (.split 9 (.leaf (.profile
  23)) (.leaf (.profile 47)))) (.split 5 (.split 9 (.leaf (.profile 23)) (.leaf (.profile 47))) (.split 9 (.leaf
  (.profile 47)) (.leaf .pruned)))) (.split 4 (.split 5 (.split 9 (.leaf (.profile 23)) (.leaf (.profile 47)))
  (.split 9 (.leaf (.profile 47)) (.leaf .pruned))) (.split 5 (.split 9 (.leaf (.profile 47)) (.leaf .pruned))
  (.leaf .pruned)))) (.split 3 (.split 4 (.split 5 (.split 9 (.leaf (.profile 23)) (.leaf (.profile 47))) (.split 9
  (.leaf (.profile 47)) (.leaf .pruned))) (.split 5 (.split 9 (.leaf (.profile 47)) (.leaf .pruned)) (.leaf
  .pruned))) (.split 4 (.split 5 (.split 9 (.leaf (.profile 47)) (.leaf .pruned)) (.leaf .pruned)) (.leaf
  .pruned)))))) (.split 6 (.split 1 (.split 2 (.split 3 (.split 4 (.split 5 (.split 9 (.leaf (.profile 28)) (.leaf
  (.profile 18))) (.split 9 (.leaf (.profile 18)) (.leaf (.profile 17)))) (.split 5 (.split 9 (.leaf (.profile 18))
  (.leaf (.profile 17))) (.split 9 (.leaf (.profile 17)) (.leaf .pruned)))) (.split 4 (.split 5 (.split 9 (.leaf
  (.profile 18)) (.leaf (.profile 17))) (.split 9 (.leaf (.profile 17)) (.leaf .pruned))) (.split 5 (.split 9
  (.leaf (.profile 17)) (.leaf .pruned)) (.leaf .pruned)))) (.split 3 (.split 4 (.split 5 (.split 9 (.leaf
  (.profile 18)) (.leaf (.profile 17))) (.split 9 (.leaf (.profile 17)) (.leaf .pruned))) (.split 5 (.split 9
  (.leaf (.profile 17)) (.leaf .pruned)) (.leaf .pruned))) (.split 4 (.split 5 (.split 9 (.leaf (.profile 17))
  (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned)))) (.split 2 (.split 3 (.split 4 (.split 5 (.split 9 (.leaf
  (.profile 18)) (.leaf (.profile 17))) (.split 9 (.leaf (.profile 17)) (.leaf .pruned))) (.split 5 (.split 9
  (.leaf (.profile 17)) (.leaf .pruned)) (.leaf .pruned))) (.split 4 (.split 5 (.split 9 (.leaf (.profile 17))
  (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned))) (.split 3 (.split 4 (.split 5 (.split 9 (.leaf (.profile 17))
  (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned)))) (.split 1 (.split 2 (.split 3 (.split 4
  (.split 5 (.split 9 (.leaf (.profile 26)) (.leaf (.profile 19))) (.split 9 (.leaf (.profile 19)) (.leaf
  .pruned))) (.split 5 (.split 9 (.leaf (.profile 19)) (.leaf .pruned)) (.leaf .pruned))) (.split 4 (.split 5
  (.split 9 (.leaf (.profile 19)) (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned))) (.split 3 (.split 4 (.split 5
  (.split 9 (.leaf (.profile 19)) (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned))) (.split 2
  (.split 3 (.split 4 (.split 5 (.split 9 (.leaf (.profile 19)) (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned))
  (.leaf .pruned)) (.split 3 (.leaf .pruned) (.leaf .pruned)))))) (.split 8 (.split 6 (.split 1 (.split 2 (.split 3
  (.split 4 (.split 5 (.split 9 (.leaf (.profile 28)) (.leaf (.profile 18))) (.split 9 (.leaf (.profile 18)) (.leaf
  (.profile 17)))) (.split 5 (.split 9 (.leaf (.profile 18)) (.leaf (.profile 17))) (.split 9 (.leaf (.profile 17))
  (.leaf .pruned)))) (.split 4 (.split 5 (.split 9 (.leaf (.profile 18)) (.leaf (.profile 17))) (.split 9 (.leaf
  (.profile 17)) (.leaf .pruned))) (.split 5 (.split 9 (.leaf (.profile 17)) (.leaf .pruned)) (.leaf .pruned))))
  (.split 3 (.split 4 (.split 5 (.split 9 (.leaf (.profile 18)) (.leaf (.profile 17))) (.split 9 (.leaf (.profile
  17)) (.leaf .pruned))) (.split 5 (.split 9 (.leaf (.profile 17)) (.leaf .pruned)) (.leaf .pruned))) (.split 4
  (.split 5 (.split 9 (.leaf (.profile 17)) (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned)))) (.split 2 (.split
  3 (.split 4 (.split 5 (.split 9 (.leaf (.profile 18)) (.leaf (.profile 17))) (.split 9 (.leaf (.profile 17))
  (.leaf .pruned))) (.split 5 (.split 9 (.leaf (.profile 17)) (.leaf .pruned)) (.leaf .pruned))) (.split 4 (.split
  5 (.split 9 (.leaf (.profile 17)) (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned))) (.split 3 (.split 4 (.split
  5 (.split 9 (.leaf (.profile 17)) (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned)))) (.split 1
  (.split 2 (.split 3 (.split 4 (.split 5 (.split 9 (.leaf (.profile 26)) (.leaf (.profile 19))) (.split 9 (.leaf
  (.profile 19)) (.leaf .pruned))) (.split 5 (.split 9 (.leaf (.profile 19)) (.leaf .pruned)) (.leaf .pruned)))
  (.split 4 (.split 5 (.split 9 (.leaf (.profile 19)) (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned))) (.split 3
  (.split 4 (.split 5 (.split 9 (.leaf (.profile 19)) (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned)) (.leaf
  .pruned))) (.split 2 (.split 3 (.split 4 (.split 5 (.split 9 (.leaf (.profile 19)) (.leaf .pruned)) (.leaf
  .pruned)) (.leaf .pruned)) (.leaf .pruned)) (.split 3 (.leaf .pruned) (.leaf .pruned))))) (.split 6 (.split 1
  (.split 2 (.split 3 (.split 4 (.split 5 (.split 9 (.leaf (.profile 22)) (.leaf (.profile 27))) (.split 9 (.leaf
  (.profile 27)) (.leaf .pruned))) (.split 5 (.split 9 (.leaf (.profile 27)) (.leaf .pruned)) (.leaf .pruned)))
  (.split 4 (.split 5 (.split 9 (.leaf (.profile 27)) (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned))) (.split 3
  (.split 4 (.split 5 (.split 9 (.leaf (.profile 27)) (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned)) (.leaf
  .pruned))) (.split 2 (.split 3 (.split 4 (.split 5 (.split 9 (.leaf (.profile 27)) (.leaf .pruned)) (.leaf
  .pruned)) (.leaf .pruned)) (.leaf .pruned)) (.split 3 (.leaf .pruned) (.leaf .pruned)))) (.split 1 (.split 2
  (.split 3 (.split 4 (.split 5 (.split 9 (.leaf (.profile 20)) (.leaf .pruned)) (.leaf .pruned)) (.leaf .pruned))
  (.leaf .pruned)) (.split 3 (.leaf .pruned) (.leaf .pruned))) (.split 2 (.split 3 (.leaf .pruned) (.leaf .pruned))
  (.split 3 (.leaf .pruned) (.leaf .pruned)))))))

theorem coversParent : IndexTerminalClosed shiftedValue parent outputs :=
  checkIndexedTerminalParent_sound shiftedValue parent outputs tree (by decide +kernel)

#assert_trust kernel coversParent
#print axioms coversParent
