import FourPairs00
import FourPairs01
import FourPairs02
import FourPairs03
import FourPairs04
import FourPairs05
import FourPairs06
import FourPairs07
import FourPairs08
import FourPairs09
import FourPairs10
import FourPairs11
import FourPairs12
import FourPairs13
import FourPairs14
import FourPairs15
import FourPairs16
import FourPairs17
import FourPairs18
import FourPairs19
import FourPairs20
import FourPairs21
import FourPairs22
import FourPairs23
import FourPairs24
import FourPairs25
import FourPairs26
import FourPairs27
import FourPairs28
import FourPairs29
import FourPairs30
import FourPairs31
import FourPairs32
import FourPairs33
import FourPairs34
import FourPairs35
import FourPairs36
import FourPairs37
import FourPairs38
import FourPairs39
import FourPairs40
import FourPairs41
import FourPairs42
import FourPairs43
import FourPairs44
import FourPairs45
import FourPairs46
import FourPairs47

namespace Ring390.Four.Numeric
open Ring390.Check

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

private theorem checked_388 : branch 388 = true := by
  apply branch_of_second (ys := []) (by decide +kernel)
  exact True.intro

private theorem checked_385 : branch 385 = true := by
  apply branch_of_second (ys := []) (by decide +kernel)
  exact True.intro

private theorem checked_380 : branch 380 = true := by
  apply branch_of_second (ys := [388, 385]) (by decide +kernel)
  exact ⟨ok_380_388, ok_380_385, True.intro⟩

private theorem checked_377 : branch 377 = true := by
  apply branch_of_second (ys := [385]) (by decide +kernel)
  exact ⟨ok_377_385, True.intro⟩

private theorem checked_368 : branch 368 = true := by
  apply branch_of_second (ys := [388, 380, 377]) (by decide +kernel)
  exact ⟨ok_368_388, ok_368_380, ok_368_377, True.intro⟩

private theorem checked_365 : branch 365 = true := by
  apply branch_of_second (ys := [385, 380, 377]) (by decide +kernel)
  exact ⟨ok_365_385, ok_365_380, ok_365_377, True.intro⟩

private theorem checked_358 : branch 358 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368]) (by decide +kernel)
  exact ⟨ok_358_388, ok_358_385, ok_358_380, ok_358_368, True.intro⟩

private theorem checked_355 : branch 355 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 368, 365]) (by decide +kernel)
  exact ⟨ok_355_388, ok_355_385, ok_355_380, ok_355_377, ok_355_368, ok_355_365, True.intro⟩

private theorem checked_338 : branch 338 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358]) (by decide +kernel)
  exact ⟨ok_338_388, ok_338_380, ok_338_377, ok_338_368, ok_338_365, ok_338_358, True.intro⟩

private theorem checked_335 : branch 335 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355]) (by decide +kernel)
  exact ⟨ok_335_385, ok_335_380, ok_335_377, ok_335_368, ok_335_365, ok_335_355, True.intro⟩

private theorem checked_328 : branch 328 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 338]) (by decide +kernel)
  exact ⟨ok_328_388, ok_328_385, ok_328_380, ok_328_368, ok_328_358, ok_328_355, ok_328_338, True.intro⟩

private theorem checked_325 : branch 325 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 338, 335]) (by decide +kernel)
  exact ⟨ok_325_388, ok_325_385, ok_325_380, ok_325_377, ok_325_365, ok_325_358, ok_325_355, ok_325_338, ok_325_335, True.intro⟩

private theorem checked_308 : branch 308 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328]) (by decide +kernel)
  exact ⟨ok_308_388, ok_308_380, ok_308_377, ok_308_368, ok_308_365, ok_308_358, ok_308_338, ok_308_335, ok_308_328, True.intro⟩

private theorem checked_305 : branch 305 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 325]) (by decide +kernel)
  exact ⟨ok_305_385, ok_305_380, ok_305_377, ok_305_368, ok_305_365, ok_305_355, ok_305_338, ok_305_335, ok_305_325, True.intro⟩

private theorem checked_302 : branch 302 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308]) (by decide +kernel)
  exact ⟨ok_302_388, ok_302_380, ok_302_377, ok_302_368, ok_302_365, ok_302_358, ok_302_338, ok_302_335, ok_302_328, ok_302_308, True.intro⟩

private theorem checked_299 : branch 299 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 325, 308, 305]) (by decide +kernel)
  exact ⟨ok_299_385, ok_299_380, ok_299_377, ok_299_368, ok_299_365, ok_299_355, ok_299_338, ok_299_335, ok_299_325, ok_299_308, ok_299_305, True.intro⟩

private theorem checked_298 : branch 298 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 338, 328, 325, 308, 302]) (by decide +kernel)
  exact ⟨ok_298_388, ok_298_385, ok_298_380, ok_298_368, ok_298_358, ok_298_355, ok_298_338, ok_298_328, ok_298_325, ok_298_308, ok_298_302, True.intro⟩

private theorem checked_295 : branch 295 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 335, 328, 325, 308, 305, 299]) (by decide +kernel)
  exact ⟨ok_295_388, ok_295_385, ok_295_380, ok_295_377, ok_295_365, ok_295_358, ok_295_355, ok_295_335, ok_295_328, ok_295_325, ok_295_308, ok_295_305, ok_295_299, True.intro⟩

private theorem checked_278 : branch 278 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298]) (by decide +kernel)
  exact ⟨ok_278_388, ok_278_380, ok_278_377, ok_278_368, ok_278_365, ok_278_358, ok_278_338, ok_278_335, ok_278_328, ok_278_308, ok_278_305, ok_278_302, ok_278_299, ok_278_298, True.intro⟩

private theorem checked_275 : branch 275 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 325, 308, 305, 302, 299, 295]) (by decide +kernel)
  exact ⟨ok_275_385, ok_275_380, ok_275_377, ok_275_368, ok_275_365, ok_275_355, ok_275_338, ok_275_335, ok_275_325, ok_275_308, ok_275_305, ok_275_302, ok_275_299, ok_275_295, True.intro⟩

private theorem checked_268 : branch 268 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 338, 328, 325, 308, 302, 298, 295, 278]) (by decide +kernel)
  exact ⟨ok_268_388, ok_268_385, ok_268_380, ok_268_368, ok_268_358, ok_268_355, ok_268_338, ok_268_328, ok_268_325, ok_268_308, ok_268_302, ok_268_298, ok_268_295, ok_268_278, True.intro⟩

private theorem checked_265 : branch 265 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 335, 328, 325, 305, 299, 298, 295, 278, 275]) (by decide +kernel)
  exact ⟨ok_265_388, ok_265_385, ok_265_380, ok_265_377, ok_265_365, ok_265_358, ok_265_355, ok_265_335, ok_265_328, ok_265_325, ok_265_305, ok_265_299, ok_265_298, ok_265_295, ok_265_278, ok_265_275, True.intro⟩

private theorem checked_250 : branch 250 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 365, 358, 355, 338, 335, 328, 325, 308, 305, 302, 298, 295, 278, 275, 268, 265]) (by decide +kernel)
  exact ⟨ok_250_388, ok_250_385, ok_250_380, ok_250_368, ok_250_365, ok_250_358, ok_250_355, ok_250_338, ok_250_335, ok_250_328, ok_250_325, ok_250_308, ok_250_305, ok_250_302, ok_250_298, ok_250_295, ok_250_278, ok_250_275, ok_250_268, ok_250_265, True.intro⟩

private theorem checked_248 : branch 248 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 268, 250]) (by decide +kernel)
  exact ⟨ok_248_388, ok_248_380, ok_248_377, ok_248_368, ok_248_365, ok_248_358, ok_248_338, ok_248_335, ok_248_328, ok_248_308, ok_248_305, ok_248_302, ok_248_299, ok_248_298, ok_248_278, ok_248_275, ok_248_268, ok_248_250, True.intro⟩

private theorem checked_247 : branch 247 = true := by
  apply branch_of_second (ys := [388, 385, 377, 365, 358, 355, 338, 335, 328, 325, 305, 302, 299, 298, 295, 275, 268, 265]) (by decide +kernel)
  exact ⟨ok_247_388, ok_247_385, ok_247_377, ok_247_365, ok_247_358, ok_247_355, ok_247_338, ok_247_335, ok_247_328, ok_247_325, ok_247_305, ok_247_302, ok_247_299, ok_247_298, ok_247_295, ok_247_275, ok_247_268, ok_247_265, True.intro⟩

private theorem checked_245 : branch 245 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 368, 365, 355, 338, 335, 325, 308, 305, 302, 299, 295, 278, 275, 265, 250, 247]) (by decide +kernel)
  exact ⟨ok_245_388, ok_245_385, ok_245_380, ok_245_377, ok_245_368, ok_245_365, ok_245_355, ok_245_338, ok_245_335, ok_245_325, ok_245_308, ok_245_305, ok_245_302, ok_245_299, ok_245_295, ok_245_278, ok_245_275, ok_245_265, ok_245_250, ok_245_247, True.intro⟩

private theorem checked_238 : branch 238 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 338, 328, 325, 308, 302, 298, 295, 278, 268, 265, 250, 248, 247]) (by decide +kernel)
  exact ⟨ok_238_388, ok_238_385, ok_238_380, ok_238_368, ok_238_358, ok_238_355, ok_238_338, ok_238_328, ok_238_325, ok_238_308, ok_238_302, ok_238_298, ok_238_295, ok_238_278, ok_238_268, ok_238_265, ok_238_250, ok_238_248, ok_238_247, True.intro⟩

private theorem checked_235 : branch 235 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 335, 328, 325, 305, 299, 298, 295, 275, 268, 265, 250, 248, 247, 245]) (by decide +kernel)
  exact ⟨ok_235_388, ok_235_385, ok_235_380, ok_235_377, ok_235_365, ok_235_358, ok_235_355, ok_235_335, ok_235_328, ok_235_325, ok_235_305, ok_235_299, ok_235_298, ok_235_295, ok_235_275, ok_235_268, ok_235_265, ok_235_250, ok_235_248, ok_235_247, ok_235_245, True.intro⟩

private theorem checked_224 : branch 224 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 268, 250, 248, 245, 238]) (by decide +kernel)
  exact ⟨ok_224_388, ok_224_380, ok_224_377, ok_224_368, ok_224_365, ok_224_358, ok_224_338, ok_224_335, ok_224_328, ok_224_308, ok_224_305, ok_224_302, ok_224_299, ok_224_298, ok_224_278, ok_224_275, ok_224_268, ok_224_250, ok_224_248, ok_224_245, ok_224_238, True.intro⟩

private theorem checked_221 : branch 221 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 325, 308, 305, 302, 299, 295, 278, 275, 265, 248, 247, 245, 235]) (by decide +kernel)
  exact ⟨ok_221_385, ok_221_380, ok_221_377, ok_221_368, ok_221_365, ok_221_355, ok_221_338, ok_221_335, ok_221_325, ok_221_308, ok_221_305, ok_221_302, ok_221_299, ok_221_295, ok_221_278, ok_221_275, ok_221_265, ok_221_248, ok_221_247, ok_221_245, ok_221_235, True.intro⟩

private theorem checked_218 : branch 218 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 268, 250, 248, 245, 238, 224]) (by decide +kernel)
  exact ⟨ok_218_388, ok_218_380, ok_218_377, ok_218_368, ok_218_365, ok_218_358, ok_218_338, ok_218_335, ok_218_328, ok_218_308, ok_218_305, ok_218_302, ok_218_299, ok_218_298, ok_218_278, ok_218_275, ok_218_268, ok_218_250, ok_218_248, ok_218_245, ok_218_238, ok_218_224, True.intro⟩

private theorem checked_215 : branch 215 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 358, 355, 338, 335, 325, 308, 305, 302, 299, 295, 278, 275, 265, 250, 248, 247, 245, 235, 224, 221]) (by decide +kernel)
  exact ⟨ok_215_385, ok_215_380, ok_215_377, ok_215_368, ok_215_365, ok_215_358, ok_215_355, ok_215_338, ok_215_335, ok_215_325, ok_215_308, ok_215_305, ok_215_302, ok_215_299, ok_215_295, ok_215_278, ok_215_275, ok_215_265, ok_215_250, ok_215_248, ok_215_247, ok_215_245, ok_215_235, ok_215_224, ok_215_221, True.intro⟩

private theorem checked_208 : branch 208 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 368, 358, 355, 338, 328, 325, 308, 302, 299, 298, 295, 278, 268, 265, 250, 248, 247, 238, 235, 224, 221, 218]) (by decide +kernel)
  exact ⟨ok_208_388, ok_208_385, ok_208_380, ok_208_377, ok_208_368, ok_208_358, ok_208_355, ok_208_338, ok_208_328, ok_208_325, ok_208_308, ok_208_302, ok_208_299, ok_208_298, ok_208_295, ok_208_278, ok_208_268, ok_208_265, ok_208_250, ok_208_248, ok_208_247, ok_208_238, ok_208_235, ok_208_224, ok_208_221, ok_208_218, True.intro⟩

private theorem checked_205 : branch 205 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 335, 328, 325, 305, 299, 298, 295, 275, 268, 265, 250, 247, 245, 238, 235, 221, 218, 215]) (by decide +kernel)
  exact ⟨ok_205_388, ok_205_385, ok_205_380, ok_205_377, ok_205_365, ok_205_358, ok_205_355, ok_205_335, ok_205_328, ok_205_325, ok_205_305, ok_205_299, ok_205_298, ok_205_295, ok_205_275, ok_205_268, ok_205_265, ok_205_250, ok_205_247, ok_205_245, ok_205_238, ok_205_235, ok_205_221, ok_205_218, ok_205_215, True.intro⟩

private theorem checked_188 : branch 188 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 268, 250, 248, 245, 238, 224, 221, 218, 215]) (by decide +kernel)
  exact ⟨ok_188_388, ok_188_380, ok_188_377, ok_188_368, ok_188_365, ok_188_358, ok_188_338, ok_188_335, ok_188_328, ok_188_308, ok_188_305, ok_188_302, ok_188_299, ok_188_298, ok_188_278, ok_188_275, ok_188_268, ok_188_250, ok_188_248, ok_188_245, ok_188_238, ok_188_224, ok_188_221, ok_188_218, ok_188_215, True.intro⟩

private theorem checked_185 : branch 185 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 328, 325, 308, 305, 302, 299, 295, 278, 275, 265, 250, 248, 247, 245, 235, 224, 221, 218, 215]) (by decide +kernel)
  exact ⟨ok_185_385, ok_185_380, ok_185_377, ok_185_368, ok_185_365, ok_185_355, ok_185_338, ok_185_335, ok_185_328, ok_185_325, ok_185_308, ok_185_305, ok_185_302, ok_185_299, ok_185_295, ok_185_278, ok_185_275, ok_185_265, ok_185_250, ok_185_248, ok_185_247, ok_185_245, ok_185_235, ok_185_224, ok_185_221, ok_185_218, ok_185_215, True.intro⟩

private theorem checked_178 : branch 178 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 338, 328, 325, 308, 302, 298, 295, 278, 268, 265, 250, 248, 247, 238, 235, 224, 208, 205, 188]) (by decide +kernel)
  exact ⟨ok_178_388, ok_178_385, ok_178_380, ok_178_368, ok_178_358, ok_178_355, ok_178_338, ok_178_328, ok_178_325, ok_178_308, ok_178_302, ok_178_298, ok_178_295, ok_178_278, ok_178_268, ok_178_265, ok_178_250, ok_178_248, ok_178_247, ok_178_238, ok_178_235, ok_178_224, ok_178_208, ok_178_205, ok_178_188, True.intro⟩

private theorem checked_175 : branch 175 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 335, 328, 325, 305, 299, 298, 295, 275, 268, 265, 250, 247, 245, 238, 235, 208, 205, 188, 185]) (by decide +kernel)
  exact ⟨ok_175_388, ok_175_385, ok_175_380, ok_175_377, ok_175_365, ok_175_358, ok_175_355, ok_175_335, ok_175_328, ok_175_325, ok_175_305, ok_175_299, ok_175_298, ok_175_295, ok_175_275, ok_175_268, ok_175_265, ok_175_250, ok_175_247, ok_175_245, ok_175_238, ok_175_235, ok_175_208, ok_175_205, ok_175_188, ok_175_185, True.intro⟩

private theorem checked_172 : branch 172 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 368, 358, 355, 338, 328, 325, 308, 302, 298, 295, 278, 268, 265, 250, 248, 247, 238, 235, 208, 205, 188, 185, 178]) (by decide +kernel)
  exact ⟨ok_172_388, ok_172_385, ok_172_380, ok_172_377, ok_172_368, ok_172_358, ok_172_355, ok_172_338, ok_172_328, ok_172_325, ok_172_308, ok_172_302, ok_172_298, ok_172_295, ok_172_278, ok_172_268, ok_172_265, ok_172_250, ok_172_248, ok_172_247, ok_172_238, ok_172_235, ok_172_208, ok_172_205, ok_172_188, ok_172_185, ok_172_178, True.intro⟩

private theorem checked_169 : branch 169 = true := by
  apply branch_of_second (ys := [388, 385, 377, 365, 358, 355, 328, 325, 305, 299, 298, 295, 275, 268, 265, 250, 247, 245, 238, 235, 215, 208, 205, 185, 178, 175]) (by decide +kernel)
  exact ⟨ok_169_388, ok_169_385, ok_169_377, ok_169_365, ok_169_358, ok_169_355, ok_169_328, ok_169_325, ok_169_305, ok_169_299, ok_169_298, ok_169_295, ok_169_275, ok_169_268, ok_169_265, ok_169_250, ok_169_247, ok_169_245, ok_169_238, ok_169_235, ok_169_215, ok_169_208, ok_169_205, ok_169_185, ok_169_178, ok_169_175, True.intro⟩

private theorem checked_158 : branch 158 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 268, 250, 248, 245, 224, 221, 218, 215, 208, 188, 185, 178, 172]) (by decide +kernel)
  exact ⟨ok_158_388, ok_158_380, ok_158_377, ok_158_368, ok_158_365, ok_158_358, ok_158_338, ok_158_335, ok_158_328, ok_158_308, ok_158_305, ok_158_302, ok_158_299, ok_158_298, ok_158_278, ok_158_275, ok_158_268, ok_158_250, ok_158_248, ok_158_245, ok_158_224, ok_158_221, ok_158_218, ok_158_215, ok_158_208, ok_158_188, ok_158_185, ok_158_178, ok_158_172, True.intro⟩

private theorem checked_155 : branch 155 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 325, 308, 305, 302, 299, 298, 295, 278, 275, 265, 250, 248, 247, 245, 224, 221, 218, 215, 205, 188, 185, 175, 169]) (by decide +kernel)
  exact ⟨ok_155_385, ok_155_380, ok_155_377, ok_155_368, ok_155_365, ok_155_355, ok_155_338, ok_155_335, ok_155_325, ok_155_308, ok_155_305, ok_155_302, ok_155_299, ok_155_298, ok_155_295, ok_155_278, ok_155_275, ok_155_265, ok_155_250, ok_155_248, ok_155_247, ok_155_245, ok_155_224, ok_155_221, ok_155_218, ok_155_215, ok_155_205, ok_155_188, ok_155_185, ok_155_175, ok_155_169, True.intro⟩

private theorem checked_148 : branch 148 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 338, 328, 325, 308, 302, 298, 295, 278, 268, 265, 250, 247, 238, 235, 224, 218, 208, 205, 188, 178, 175, 172, 169, 158]) (by decide +kernel)
  exact ⟨ok_148_388, ok_148_385, ok_148_380, ok_148_368, ok_148_358, ok_148_355, ok_148_338, ok_148_328, ok_148_325, ok_148_308, ok_148_302, ok_148_298, ok_148_295, ok_148_278, ok_148_268, ok_148_265, ok_148_250, ok_148_247, ok_148_238, ok_148_235, ok_148_224, ok_148_218, ok_148_208, ok_148_205, ok_148_188, ok_148_178, ok_148_175, ok_148_172, ok_148_169, ok_148_158, True.intro⟩

private theorem checked_146 : branch 146 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 268, 248, 245, 238, 224, 221, 218, 215, 208, 188, 185, 178, 172, 158, 155, 148]) (by decide +kernel)
  exact ⟨ok_146_388, ok_146_380, ok_146_377, ok_146_368, ok_146_365, ok_146_358, ok_146_338, ok_146_335, ok_146_328, ok_146_308, ok_146_305, ok_146_302, ok_146_299, ok_146_298, ok_146_278, ok_146_275, ok_146_268, ok_146_248, ok_146_245, ok_146_238, ok_146_224, ok_146_221, ok_146_218, ok_146_215, ok_146_208, ok_146_188, ok_146_185, ok_146_178, ok_146_172, ok_146_158, ok_146_155, ok_146_148, True.intro⟩

private theorem checked_145 : branch 145 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 335, 328, 325, 305, 299, 298, 295, 275, 268, 265, 250, 247, 238, 235, 221, 215, 208, 205, 185, 178, 175, 172, 169, 158, 155]) (by decide +kernel)
  exact ⟨ok_145_388, ok_145_385, ok_145_380, ok_145_377, ok_145_365, ok_145_358, ok_145_355, ok_145_335, ok_145_328, ok_145_325, ok_145_305, ok_145_299, ok_145_298, ok_145_295, ok_145_275, ok_145_268, ok_145_265, ok_145_250, ok_145_247, ok_145_238, ok_145_235, ok_145_221, ok_145_215, ok_145_208, ok_145_205, ok_145_185, ok_145_178, ok_145_175, ok_145_172, ok_145_169, ok_145_158, ok_145_155, True.intro⟩

private theorem checked_143 : branch 143 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 368, 365, 358, 355, 338, 335, 328, 325, 308, 305, 302, 299, 298, 295, 278, 275, 268, 265, 248, 245, 238, 235, 224, 221, 218, 215, 208, 205, 188, 185, 178, 175, 169, 158, 155, 148, 145]) (by decide +kernel)
  exact ⟨ok_143_388, ok_143_385, ok_143_380, ok_143_377, ok_143_368, ok_143_365, ok_143_358, ok_143_355, ok_143_338, ok_143_335, ok_143_328, ok_143_325, ok_143_308, ok_143_305, ok_143_302, ok_143_299, ok_143_298, ok_143_295, ok_143_278, ok_143_275, ok_143_268, ok_143_265, ok_143_248, ok_143_245, ok_143_238, ok_143_235, ok_143_224, ok_143_221, ok_143_218, ok_143_215, ok_143_208, ok_143_205, ok_143_188, ok_143_185, ok_143_178, ok_143_175, ok_143_169, ok_143_158, ok_143_155, ok_143_148, ok_143_145, True.intro⟩

private theorem checked_128 : branch 128 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 250, 248, 245, 238, 224, 221, 218, 215, 208, 188, 185, 178, 172, 158, 155, 148, 146, 143]) (by decide +kernel)
  exact ⟨ok_128_388, ok_128_380, ok_128_377, ok_128_368, ok_128_365, ok_128_358, ok_128_338, ok_128_335, ok_128_328, ok_128_308, ok_128_305, ok_128_302, ok_128_299, ok_128_298, ok_128_278, ok_128_275, ok_128_250, ok_128_248, ok_128_245, ok_128_238, ok_128_224, ok_128_221, ok_128_218, ok_128_215, ok_128_208, ok_128_188, ok_128_185, ok_128_178, ok_128_172, ok_128_158, ok_128_155, ok_128_148, ok_128_146, ok_128_143, True.intro⟩

private theorem checked_125 : branch 125 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 325, 308, 305, 302, 299, 295, 278, 275, 248, 245, 235, 224, 221, 218, 215, 205, 188, 185, 175, 169, 158, 155, 146, 145, 143]) (by decide +kernel)
  exact ⟨ok_125_385, ok_125_380, ok_125_377, ok_125_368, ok_125_365, ok_125_355, ok_125_338, ok_125_335, ok_125_325, ok_125_308, ok_125_305, ok_125_302, ok_125_299, ok_125_295, ok_125_278, ok_125_275, ok_125_248, ok_125_245, ok_125_235, ok_125_224, ok_125_221, ok_125_218, ok_125_215, ok_125_205, ok_125_188, ok_125_185, ok_125_175, ok_125_169, ok_125_158, ok_125_155, ok_125_146, ok_125_145, ok_125_143, True.intro⟩

private theorem checked_118 : branch 118 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 365, 358, 355, 338, 328, 325, 308, 302, 298, 295, 268, 265, 250, 248, 247, 238, 235, 224, 218, 208, 205, 188, 178, 175, 172, 169, 158, 148, 146, 145, 143, 128]) (by decide +kernel)
  exact ⟨ok_118_388, ok_118_385, ok_118_380, ok_118_368, ok_118_365, ok_118_358, ok_118_355, ok_118_338, ok_118_328, ok_118_325, ok_118_308, ok_118_302, ok_118_298, ok_118_295, ok_118_268, ok_118_265, ok_118_250, ok_118_248, ok_118_247, ok_118_238, ok_118_235, ok_118_224, ok_118_218, ok_118_208, ok_118_205, ok_118_188, ok_118_178, ok_118_175, ok_118_172, ok_118_169, ok_118_158, ok_118_148, ok_118_146, ok_118_145, ok_118_143, ok_118_128, True.intro⟩

private theorem checked_115 : branch 115 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 335, 328, 325, 305, 299, 298, 295, 268, 265, 250, 247, 245, 238, 235, 221, 215, 208, 205, 185, 178, 175, 172, 169, 155, 148, 145, 143, 128, 125]) (by decide +kernel)
  exact ⟨ok_115_388, ok_115_385, ok_115_380, ok_115_377, ok_115_365, ok_115_358, ok_115_355, ok_115_335, ok_115_328, ok_115_325, ok_115_305, ok_115_299, ok_115_298, ok_115_295, ok_115_268, ok_115_265, ok_115_250, ok_115_247, ok_115_245, ok_115_238, ok_115_235, ok_115_221, ok_115_215, ok_115_208, ok_115_205, ok_115_185, ok_115_178, ok_115_175, ok_115_172, ok_115_169, ok_115_155, ok_115_148, ok_115_145, ok_115_143, ok_115_128, ok_115_125, True.intro⟩

private theorem checked_98 : branch 98 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 278, 275, 268, 250, 248, 245, 238, 224, 221, 218, 215, 208, 188, 185, 178, 172, 158, 155, 148, 146, 143, 128, 125, 118]) (by decide +kernel)
  exact ⟨ok_98_388, ok_98_380, ok_98_377, ok_98_368, ok_98_365, ok_98_358, ok_98_338, ok_98_335, ok_98_328, ok_98_308, ok_98_305, ok_98_302, ok_98_299, ok_98_278, ok_98_275, ok_98_268, ok_98_250, ok_98_248, ok_98_245, ok_98_238, ok_98_224, ok_98_221, ok_98_218, ok_98_215, ok_98_208, ok_98_188, ok_98_185, ok_98_178, ok_98_172, ok_98_158, ok_98_155, ok_98_148, ok_98_146, ok_98_143, ok_98_128, ok_98_125, ok_98_118, True.intro⟩

private theorem checked_95 : branch 95 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 325, 308, 305, 302, 299, 278, 275, 265, 250, 248, 247, 245, 238, 235, 224, 221, 218, 215, 205, 188, 185, 175, 169, 158, 155, 146, 145, 143, 128, 125, 115]) (by decide +kernel)
  exact ⟨ok_95_385, ok_95_380, ok_95_377, ok_95_368, ok_95_365, ok_95_355, ok_95_338, ok_95_335, ok_95_325, ok_95_308, ok_95_305, ok_95_302, ok_95_299, ok_95_278, ok_95_275, ok_95_265, ok_95_250, ok_95_248, ok_95_247, ok_95_245, ok_95_238, ok_95_235, ok_95_224, ok_95_221, ok_95_218, ok_95_215, ok_95_205, ok_95_188, ok_95_185, ok_95_175, ok_95_169, ok_95_158, ok_95_155, ok_95_146, ok_95_145, ok_95_143, ok_95_128, ok_95_125, ok_95_115, True.intro⟩

private theorem checked_94 : branch 94 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 338, 328, 325, 308, 298, 295, 278, 268, 265, 250, 248, 247, 238, 235, 224, 218, 208, 205, 178, 175, 172, 169, 158, 148, 146, 145, 128, 118, 115, 98]) (by decide +kernel)
  exact ⟨ok_94_388, ok_94_385, ok_94_380, ok_94_368, ok_94_358, ok_94_355, ok_94_338, ok_94_328, ok_94_325, ok_94_308, ok_94_298, ok_94_295, ok_94_278, ok_94_268, ok_94_265, ok_94_250, ok_94_248, ok_94_247, ok_94_238, ok_94_235, ok_94_224, ok_94_218, ok_94_208, ok_94_205, ok_94_178, ok_94_175, ok_94_172, ok_94_169, ok_94_158, ok_94_148, ok_94_146, ok_94_145, ok_94_128, ok_94_118, ok_94_115, ok_94_98, True.intro⟩

private theorem checked_91 : branch 91 = true := by
  apply branch_of_second (ys := [388, 385, 377, 365, 358, 355, 338, 335, 328, 325, 298, 295, 275, 268, 265, 250, 247, 245, 238, 235, 221, 215, 208, 205, 185, 178, 175, 172, 169, 155, 148, 146, 145, 143, 125, 118, 115, 95]) (by decide +kernel)
  exact ⟨ok_91_388, ok_91_385, ok_91_377, ok_91_365, ok_91_358, ok_91_355, ok_91_338, ok_91_335, ok_91_328, ok_91_325, ok_91_298, ok_91_295, ok_91_275, ok_91_268, ok_91_265, ok_91_250, ok_91_247, ok_91_245, ok_91_238, ok_91_235, ok_91_221, ok_91_215, ok_91_208, ok_91_205, ok_91_185, ok_91_178, ok_91_175, ok_91_172, ok_91_169, ok_91_155, ok_91_148, ok_91_146, ok_91_145, ok_91_143, ok_91_125, ok_91_118, ok_91_115, ok_91_95, True.intro⟩

private theorem checked_88 : branch 88 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 338, 335, 328, 325, 298, 295, 278, 268, 265, 250, 248, 247, 238, 235, 224, 218, 208, 205, 188, 178, 175, 172, 169, 158, 148, 146, 145, 143, 128, 118, 115, 98, 94]) (by decide +kernel)
  exact ⟨ok_88_388, ok_88_385, ok_88_380, ok_88_368, ok_88_358, ok_88_355, ok_88_338, ok_88_335, ok_88_328, ok_88_325, ok_88_298, ok_88_295, ok_88_278, ok_88_268, ok_88_265, ok_88_250, ok_88_248, ok_88_247, ok_88_238, ok_88_235, ok_88_224, ok_88_218, ok_88_208, ok_88_205, ok_88_188, ok_88_178, ok_88_175, ok_88_172, ok_88_169, ok_88_158, ok_88_148, ok_88_146, ok_88_145, ok_88_143, ok_88_128, ok_88_118, ok_88_115, ok_88_98, ok_88_94, True.intro⟩

private theorem checked_85 : branch 85 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 335, 328, 325, 299, 298, 295, 275, 268, 265, 250, 247, 245, 238, 235, 221, 215, 208, 205, 185, 178, 175, 172, 169, 155, 148, 145, 143, 125, 118, 115, 98, 95, 94, 91]) (by decide +kernel)
  exact ⟨ok_85_388, ok_85_385, ok_85_380, ok_85_377, ok_85_365, ok_85_358, ok_85_355, ok_85_335, ok_85_328, ok_85_325, ok_85_299, ok_85_298, ok_85_295, ok_85_275, ok_85_268, ok_85_265, ok_85_250, ok_85_247, ok_85_245, ok_85_238, ok_85_235, ok_85_221, ok_85_215, ok_85_208, ok_85_205, ok_85_185, ok_85_178, ok_85_175, ok_85_172, ok_85_169, ok_85_155, ok_85_148, ok_85_145, ok_85_143, ok_85_125, ok_85_118, ok_85_115, ok_85_98, ok_85_95, ok_85_94, ok_85_91, True.intro⟩

private theorem checked_68 : branch 68 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 308, 305, 302, 299, 298, 278, 275, 268, 250, 248, 245, 238, 224, 221, 218, 215, 208, 188, 185, 178, 172, 158, 155, 148, 146, 143, 128, 125, 118, 98, 95, 94, 88]) (by decide +kernel)
  exact ⟨ok_68_388, ok_68_380, ok_68_377, ok_68_368, ok_68_365, ok_68_358, ok_68_338, ok_68_335, ok_68_308, ok_68_305, ok_68_302, ok_68_299, ok_68_298, ok_68_278, ok_68_275, ok_68_268, ok_68_250, ok_68_248, ok_68_245, ok_68_238, ok_68_224, ok_68_221, ok_68_218, ok_68_215, ok_68_208, ok_68_188, ok_68_185, ok_68_178, ok_68_172, ok_68_158, ok_68_155, ok_68_148, ok_68_146, ok_68_143, ok_68_128, ok_68_125, ok_68_118, ok_68_98, ok_68_95, ok_68_94, ok_68_88, True.intro⟩

private theorem checked_65 : branch 65 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 308, 305, 302, 299, 295, 278, 275, 265, 250, 248, 247, 245, 235, 224, 221, 218, 215, 208, 205, 188, 185, 175, 169, 158, 155, 146, 145, 143, 128, 125, 115, 98, 95, 91, 85]) (by decide +kernel)
  exact ⟨ok_65_385, ok_65_380, ok_65_377, ok_65_368, ok_65_365, ok_65_355, ok_65_338, ok_65_335, ok_65_308, ok_65_305, ok_65_302, ok_65_299, ok_65_295, ok_65_278, ok_65_275, ok_65_265, ok_65_250, ok_65_248, ok_65_247, ok_65_245, ok_65_235, ok_65_224, ok_65_221, ok_65_218, ok_65_215, ok_65_208, ok_65_205, ok_65_188, ok_65_185, ok_65_175, ok_65_169, ok_65_158, ok_65_155, ok_65_146, ok_65_145, ok_65_143, ok_65_128, ok_65_125, ok_65_115, ok_65_98, ok_65_95, ok_65_91, ok_65_85, True.intro⟩

private theorem checked_58 : branch 58 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 328, 325, 308, 305, 302, 298, 295, 278, 268, 265, 250, 248, 247, 238, 235, 224, 218, 208, 205, 188, 178, 175, 172, 169, 158, 148, 146, 145, 143, 128, 118, 115, 98, 94, 91, 88, 85, 68]) (by decide +kernel)
  exact ⟨ok_58_388, ok_58_385, ok_58_380, ok_58_368, ok_58_358, ok_58_355, ok_58_328, ok_58_325, ok_58_308, ok_58_305, ok_58_302, ok_58_298, ok_58_295, ok_58_278, ok_58_268, ok_58_265, ok_58_250, ok_58_248, ok_58_247, ok_58_238, ok_58_235, ok_58_224, ok_58_218, ok_58_208, ok_58_205, ok_58_188, ok_58_178, ok_58_175, ok_58_172, ok_58_169, ok_58_158, ok_58_148, ok_58_146, ok_58_145, ok_58_143, ok_58_128, ok_58_118, ok_58_115, ok_58_98, ok_58_94, ok_58_91, ok_58_88, ok_58_85, ok_58_68, True.intro⟩

private theorem checked_55 : branch 55 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 328, 325, 305, 302, 299, 298, 295, 275, 268, 265, 250, 247, 245, 238, 235, 224, 221, 215, 208, 205, 185, 178, 175, 172, 169, 155, 148, 146, 145, 143, 125, 118, 115, 95, 94, 91, 88, 85, 68, 65]) (by decide +kernel)
  exact ⟨ok_55_388, ok_55_385, ok_55_380, ok_55_377, ok_55_365, ok_55_358, ok_55_355, ok_55_328, ok_55_325, ok_55_305, ok_55_302, ok_55_299, ok_55_298, ok_55_295, ok_55_275, ok_55_268, ok_55_265, ok_55_250, ok_55_247, ok_55_245, ok_55_238, ok_55_235, ok_55_224, ok_55_221, ok_55_215, ok_55_208, ok_55_205, ok_55_185, ok_55_178, ok_55_175, ok_55_172, ok_55_169, ok_55_155, ok_55_148, ok_55_146, ok_55_145, ok_55_143, ok_55_125, ok_55_118, ok_55_115, ok_55_95, ok_55_94, ok_55_91, ok_55_88, ok_55_85, ok_55_68, ok_55_65, True.intro⟩

private theorem checked_38 : branch 38 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 268, 250, 248, 245, 238, 224, 221, 218, 215, 208, 188, 185, 178, 172, 158, 155, 148, 146, 143, 128, 125, 118, 98, 95, 94, 88, 68, 65, 58]) (by decide +kernel)
  exact ⟨ok_38_388, ok_38_380, ok_38_377, ok_38_368, ok_38_365, ok_38_338, ok_38_335, ok_38_328, ok_38_308, ok_38_305, ok_38_302, ok_38_299, ok_38_298, ok_38_278, ok_38_275, ok_38_268, ok_38_250, ok_38_248, ok_38_245, ok_38_238, ok_38_224, ok_38_221, ok_38_218, ok_38_215, ok_38_208, ok_38_188, ok_38_185, ok_38_178, ok_38_172, ok_38_158, ok_38_155, ok_38_148, ok_38_146, ok_38_143, ok_38_128, ok_38_125, ok_38_118, ok_38_98, ok_38_95, ok_38_94, ok_38_88, ok_38_68, ok_38_65, ok_38_58, True.intro⟩

private theorem checked_35 : branch 35 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 338, 335, 325, 308, 305, 302, 299, 295, 278, 275, 265, 250, 248, 247, 245, 235, 224, 221, 218, 215, 205, 188, 185, 178, 175, 169, 158, 155, 146, 145, 143, 128, 125, 115, 98, 95, 91, 85, 68, 65, 55]) (by decide +kernel)
  exact ⟨ok_35_385, ok_35_380, ok_35_377, ok_35_368, ok_35_365, ok_35_338, ok_35_335, ok_35_325, ok_35_308, ok_35_305, ok_35_302, ok_35_299, ok_35_295, ok_35_278, ok_35_275, ok_35_265, ok_35_250, ok_35_248, ok_35_247, ok_35_245, ok_35_235, ok_35_224, ok_35_221, ok_35_218, ok_35_215, ok_35_205, ok_35_188, ok_35_185, ok_35_178, ok_35_175, ok_35_169, ok_35_158, ok_35_155, ok_35_146, ok_35_145, ok_35_143, ok_35_128, ok_35_125, ok_35_115, ok_35_98, ok_35_95, ok_35_91, ok_35_85, ok_35_68, ok_35_65, ok_35_55, True.intro⟩

private theorem checked_28 : branch 28 = true := by
  apply branch_of_second (ys := [388, 385, 380, 358, 355, 338, 328, 325, 308, 302, 298, 295, 278, 275, 268, 265, 250, 248, 247, 238, 235, 224, 218, 208, 205, 188, 178, 175, 172, 169, 158, 148, 146, 145, 143, 128, 118, 115, 98, 94, 91, 88, 85, 68, 58, 55, 38]) (by decide +kernel)
  exact ⟨ok_28_388, ok_28_385, ok_28_380, ok_28_358, ok_28_355, ok_28_338, ok_28_328, ok_28_325, ok_28_308, ok_28_302, ok_28_298, ok_28_295, ok_28_278, ok_28_275, ok_28_268, ok_28_265, ok_28_250, ok_28_248, ok_28_247, ok_28_238, ok_28_235, ok_28_224, ok_28_218, ok_28_208, ok_28_205, ok_28_188, ok_28_178, ok_28_175, ok_28_172, ok_28_169, ok_28_158, ok_28_148, ok_28_146, ok_28_145, ok_28_143, ok_28_128, ok_28_118, ok_28_115, ok_28_98, ok_28_94, ok_28_91, ok_28_88, ok_28_85, ok_28_68, ok_28_58, ok_28_55, ok_28_38, True.intro⟩

private theorem checked_25 : branch 25 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 358, 355, 335, 328, 325, 305, 299, 298, 295, 275, 268, 265, 250, 247, 245, 238, 235, 221, 215, 208, 205, 185, 178, 175, 172, 169, 155, 148, 145, 143, 125, 118, 115, 95, 94, 91, 88, 85, 65, 58, 55, 38, 35]) (by decide +kernel)
  exact ⟨ok_25_388, ok_25_385, ok_25_380, ok_25_377, ok_25_358, ok_25_355, ok_25_335, ok_25_328, ok_25_325, ok_25_305, ok_25_299, ok_25_298, ok_25_295, ok_25_275, ok_25_268, ok_25_265, ok_25_250, ok_25_247, ok_25_245, ok_25_238, ok_25_235, ok_25_221, ok_25_215, ok_25_208, ok_25_205, ok_25_185, ok_25_178, ok_25_175, ok_25_172, ok_25_169, ok_25_155, ok_25_148, ok_25_145, ok_25_143, ok_25_125, ok_25_118, ok_25_115, ok_25_95, ok_25_94, ok_25_91, ok_25_88, ok_25_85, ok_25_65, ok_25_58, ok_25_55, ok_25_38, ok_25_35, True.intro⟩

private theorem checked_16 : branch 16 = true := by
  apply branch_of_second (ys := [388, 385, 368, 358, 355, 338, 328, 325, 308, 302, 298, 295, 278, 268, 265, 250, 248, 247, 238, 235, 224, 221, 218, 208, 205, 188, 185, 178, 175, 172, 169, 158, 148, 146, 145, 128, 118, 115, 98, 94, 91, 88, 85, 68, 58, 55, 38, 28, 25]) (by decide +kernel)
  exact ⟨ok_16_388, ok_16_385, ok_16_368, ok_16_358, ok_16_355, ok_16_338, ok_16_328, ok_16_325, ok_16_308, ok_16_302, ok_16_298, ok_16_295, ok_16_278, ok_16_268, ok_16_265, ok_16_250, ok_16_248, ok_16_247, ok_16_238, ok_16_235, ok_16_224, ok_16_221, ok_16_218, ok_16_208, ok_16_205, ok_16_188, ok_16_185, ok_16_178, ok_16_175, ok_16_172, ok_16_169, ok_16_158, ok_16_148, ok_16_146, ok_16_145, ok_16_128, ok_16_118, ok_16_115, ok_16_98, ok_16_94, ok_16_91, ok_16_88, ok_16_85, ok_16_68, ok_16_58, ok_16_55, ok_16_38, ok_16_28, ok_16_25, True.intro⟩

private theorem checked_13 : branch 13 = true := by
  apply branch_of_second (ys := [388, 385, 368, 365, 358, 355, 338, 335, 328, 325, 308, 305, 299, 298, 295, 278, 275, 268, 265, 250, 248, 247, 245, 238, 235, 221, 218, 215, 208, 205, 188, 185, 178, 175, 172, 169, 158, 155, 148, 145, 143, 128, 125, 118, 115, 98, 95, 94, 91, 88, 85, 68, 65, 58, 55, 38, 35, 28, 25]) (by decide +kernel)
  exact ⟨ok_13_388, ok_13_385, ok_13_368, ok_13_365, ok_13_358, ok_13_355, ok_13_338, ok_13_335, ok_13_328, ok_13_325, ok_13_308, ok_13_305, ok_13_299, ok_13_298, ok_13_295, ok_13_278, ok_13_275, ok_13_268, ok_13_265, ok_13_250, ok_13_248, ok_13_247, ok_13_245, ok_13_238, ok_13_235, ok_13_221, ok_13_218, ok_13_215, ok_13_208, ok_13_205, ok_13_188, ok_13_185, ok_13_178, ok_13_175, ok_13_172, ok_13_169, ok_13_158, ok_13_155, ok_13_148, ok_13_145, ok_13_143, ok_13_128, ok_13_125, ok_13_118, ok_13_115, ok_13_98, ok_13_95, ok_13_94, ok_13_91, ok_13_88, ok_13_85, ok_13_68, ok_13_65, ok_13_58, ok_13_55, ok_13_38, ok_13_35, ok_13_28, ok_13_25, True.intro⟩

private theorem checked_8 : branch 8 = true := by
  apply branch_of_second (ys := [380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 268, 250, 248, 245, 238, 224, 221, 218, 215, 208, 188, 185, 178, 172, 158, 155, 148, 146, 143, 128, 125, 118, 98, 95, 94, 88, 68, 65, 58, 38, 35, 28]) (by decide +kernel)
  exact ⟨ok_8_380, ok_8_377, ok_8_368, ok_8_365, ok_8_358, ok_8_338, ok_8_335, ok_8_328, ok_8_308, ok_8_305, ok_8_302, ok_8_299, ok_8_298, ok_8_278, ok_8_275, ok_8_268, ok_8_250, ok_8_248, ok_8_245, ok_8_238, ok_8_224, ok_8_221, ok_8_218, ok_8_215, ok_8_208, ok_8_188, ok_8_185, ok_8_178, ok_8_172, ok_8_158, ok_8_155, ok_8_148, ok_8_146, ok_8_143, ok_8_128, ok_8_125, ok_8_118, ok_8_98, ok_8_95, ok_8_94, ok_8_88, ok_8_68, ok_8_65, ok_8_58, ok_8_38, ok_8_35, ok_8_28, True.intro⟩

private theorem checked_5 : branch 5 = true := by
  apply branch_of_second (ys := [380, 377, 368, 365, 355, 338, 335, 325, 308, 305, 302, 299, 295, 278, 275, 265, 250, 248, 247, 245, 235, 224, 221, 218, 215, 205, 188, 185, 175, 169, 158, 155, 148, 146, 145, 143, 128, 125, 115, 98, 95, 91, 85, 68, 65, 55, 38, 35, 25, 13]) (by decide +kernel)
  exact ⟨ok_5_380, ok_5_377, ok_5_368, ok_5_365, ok_5_355, ok_5_338, ok_5_335, ok_5_325, ok_5_308, ok_5_305, ok_5_302, ok_5_299, ok_5_295, ok_5_278, ok_5_275, ok_5_265, ok_5_250, ok_5_248, ok_5_247, ok_5_245, ok_5_235, ok_5_224, ok_5_221, ok_5_218, ok_5_215, ok_5_205, ok_5_188, ok_5_185, ok_5_175, ok_5_169, ok_5_158, ok_5_155, ok_5_148, ok_5_146, ok_5_145, ok_5_143, ok_5_128, ok_5_125, ok_5_115, ok_5_98, ok_5_95, ok_5_91, ok_5_85, ok_5_68, ok_5_65, ok_5_55, ok_5_38, ok_5_35, ok_5_25, ok_5_13, True.intro⟩

theorem verified : verify = true := by
  apply verify_of_all
  rw [show members 390 (eligible 7 startPool) = [388, 385, 380, 377, 368, 365, 358, 355, 338, 335, 328, 325, 308, 305, 302, 299, 298, 295, 278, 275, 268, 265, 250, 248, 247, 245, 238, 235, 224, 221, 218, 215, 208, 205, 188, 185, 178, 175, 172, 169, 158, 155, 148, 146, 145, 143, 128, 125, 118, 115, 98, 95, 94, 91, 88, 85, 68, 65, 58, 55, 38, 35, 28, 25, 16, 13, 8, 5] by decide +kernel]
  apply fromEvery
  exact ⟨checked_388, checked_385, checked_380, checked_377, checked_368, checked_365, checked_358, checked_355, checked_338, checked_335, checked_328, checked_325, checked_308, checked_305, checked_302, checked_299, checked_298, checked_295, checked_278, checked_275, checked_268, checked_265, checked_250, checked_248, checked_247, checked_245, checked_238, checked_235, checked_224, checked_221, checked_218, checked_215, checked_208, checked_205, checked_188, checked_185, checked_178, checked_175, checked_172, checked_169, checked_158, checked_155, checked_148, checked_146, checked_145, checked_143, checked_128, checked_125, checked_118, checked_115, checked_98, checked_95, checked_94, checked_91, checked_88, checked_85, checked_68, checked_65, checked_58, checked_55, checked_38, checked_35, checked_28, checked_25, checked_16, checked_13, checked_8, checked_5, True.intro⟩

#print axioms verified

end Ring390.Four.Numeric
